"""Use lake env python -I -S verification/recheck82.py after building V81Bridge and V8.
Rebuild just the new graph into a fresh directory. Output files are temporary."""
import os, re, subprocess, tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
env = os.environ.copy()
done = set()
def check(src):
    if src in done:
        return
    code = src.read_text(encoding='utf-8')
    for mod in re.findall(r'^import (Proof82\.\w+)', code, re.M):
        check(Path(*mod.split('.')).with_suffix('.lean'))
    target = Path(tmp) / src.with_suffix('.olean')
    target.parent.mkdir(exist_ok=True, parents=True)
    run = subprocess.run(['lean','-j2','-s','65536','-o',str(target),str(src)],
                         env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out = run.stdout.decode().replace('\r\n','\n')
    print(src,run.returncode,flush=True)
    if run.returncode or any(x in out for x in ('sorryAx','error:','warning:')):
        raise SystemExit(out)
    if src.name == 'V82.lean':
        names = re.findall(r'^#print axioms (\S+)',code,re.M)
        lines = out.splitlines()
        if len(names) != 25 or len(lines) != len(names):
            raise SystemExit(out)
        for name, line in zip(names,lines):
            if line != f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]":
                raise SystemExit(line)
        print(out,end='')
    if src.name == 'Inspect82.lean':
        print(out,end='')
    done.add(src)
with tempfile.TemporaryDirectory(dir='.') as tmp:
    env['LEAN_PATH'] = os.pathsep.join([str(Path(tmp).resolve()),env.get('LEAN_PATH','')])
    check(Path('V82.lean'))
    check(Path('verification/Inspect82.lean'))
    if set(Path('Proof82').glob('*.lean')) - done:
        raise SystemExit('Unreachable module')
print('New graph verified.')
