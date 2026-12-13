"""Perturb data in temporary copies only. The independent audit must reject both."""
from pathlib import Path
import re, subprocess, sys, tempfile, shutil

def run(tmp):
    return subprocess.run([sys.executable, '-I','-S', str(Path('verification/digits.py').resolve())],
                          cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)

with tempfile.TemporaryDirectory() as name:
    tmp = Path(name)
    (tmp/'Gap').mkdir()
    (tmp/'search').mkdir()
    for p in [Path('search/data'),Path('Gap/Four.lean'),Path('Gap/Coeff.lean'),*Path('Gap').glob('Aux*.lean')]:
        shutil.copyfile(p,tmp/p)
    ref = run(tmp)
    if ref.returncode:
        raise RuntimeError(ref.stderr)
    for f,pattern in [('search/data',r'(\[\s*\[\s*\[\s*)(-?\d+)'),
                      ('Gap/Four.lean', r'(def four12 : Tab :=\s*\[\[)(-?\d+)')]:
        file = tmp/f
        orig = file.read_text(encoding='utf-8')
        alt = re.sub(pattern,lambda m:m[1]+str(int(m[2])+1),orig,count=1)
        if alt==orig: raise RuntimeError('no mutation')
        file.write_text(alt,encoding='utf-8')
        p = run(tmp)
        file.write_text(orig,encoding='utf-8')
        if p.returncode==0 or 'ValueError: certificate mismatch' not in p.stderr:
            raise RuntimeError('negative control failed')
        print(f, 'unit perturbation rejected')
