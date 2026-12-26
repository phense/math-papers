#!/usr/bin/env bash
# Run from any directory. Verify the standalone manuscript package.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_MIN_STACK=67108864
ulimit -Ss 65520
base=.lake/packages/VonKochPrimeError/02-von-koch-prime-error/lean/checks
lake build
lake build PaperLib.NumberTheory.LSeries.RiemannHypothesis
for item in StandardImports Audit Paper02 Pillar; do
  lake env lean "checks/$item.lean" >".lake/test$item.txt"
done
python3 - <<'PY'
from pathlib import Path
import re
for item in ['Audit', 'Paper02', 'Pillar']:
    src = Path('checks/'+item+'.lean').read_text()
    log = Path('.lake/test'+item+'.txt').read_text()
    names = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log)
    assert len(set(names)) == len(names) == src.count('#print axioms') == src.count('#check '), item
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    if item == 'Pillar':
        allowed.add('_private.PaperLib.NumberTheory.LSeries.RiemannHypothesis.0.PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx')
    for record in re.findall(r"depends on axioms: \[([^\]]+)\]", log):
        used = set(' '.join(record.split()).split(', '))
        assert (used <= allowed if item == 'Audit' else used == allowed), used
    print(item, len(names))

# Match the explicit declarations in our column-zero Lean source convention.
# Recursors, equations and other compiler-generated declarations have no such line.
decls, helpers = set(), set()
for p in [Path('OneSidedSmoothing.lean'), *Path('OneSidedSmoothing').glob('*.lean')]:
    ns = []
    for line in p.read_text().splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end ') and ns and line.split()[1] == ns[-1]:
            ns.pop()
        match = re.match(r'^(?:@\[[^]]+\] )?(private )?(?:noncomputable )?'
                         r'(?:theorem|lemma|def|structure|class|inductive|abbrev) ([^\s(:{]+)', line)
        if match:
            name = '.'.join([*ns, match[2]])
            if match[1]:
                helpers.add('_private.' + '.'.join(p.with_suffix('').parts) + '.0.' + name)
            else:
                decls.add(name)
audited = {line.split()[1] for f in ['Audit', 'Paper02']
           for line in Path('checks/'+f+'.lean').read_text().splitlines()
           if line.startswith('#check MathPapers.OneSidedSmoothing.')}
assert decls == audited, (decls - audited, audited - decls)
Path('.lake/source02a.txt').write_text(''.join(n+'\n' for n in sorted(decls | helpers)))
print(len(decls), 'public declarations and', len(helpers), 'private helpers')
PY
lake env lean --run "$base/ExportRoots.lean" OneSidedSmoothing >.lake/roots02a.txt
lake env lean --run checks/Replay.lean OneSidedSmoothing .lake/roots02a.txt | tee .lake/replay.log
lake env python3 - <<'PY' | tee .lake/nanoda.log
from pathlib import Path
import subprocess as sp
import json
bin = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
roots = Path('.lake/roots02a.txt').read_text().splitlines()
focus = ["MathPapers.OneSidedSmoothing." + name for name in [
    "optimal_smoothing", "Entire.optimal_density", "Histogram.exact_rational_series",
    "Histogram.certified_interval", "Response.exact_gain", "FromPaper02.exact_second_bounds",
    "FromPaper02.exact_second_cost", "Best.stability", "Response.kolmogorov",
    "Response.solve_response", "Histogram.rational_characterization"]]
assert set(focus) <= set(roots) and len(roots) == len(set(roots))
conf = json.loads(Path(".lake/packages/VonKochPrimeError/02-von-koch-prime-error/lean/checks/Nanoda.json").read_text())
conf['pp_declars'] = focus
assert set(conf['permitted_axioms']) == {"propext", "Classical.choice", "Quot.sound"}
assert conf["unpermitted_axiom_hard_error"]
out = Path('.lake/nanoda02a.json')
out.write_text(json.dumps(conf))
print('Exporting', len(roots), 'logical declarations', flush=True)
with sp.Popen([bin/"leanexport", "OneSidedSmoothing", "--", *roots], stdout=sp.PIPE) as export:
    with sp.Popen([bin/"nanoda_bin", out], stdin=export.stdout) as checker:
        export.stdout.close()
        status = (export.wait(), checker.wait())
        print('Export and checker exit codes', status)
        if status != (0, 0):
            raise SystemExit(1)
PY
