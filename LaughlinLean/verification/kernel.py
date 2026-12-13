"""Portable sequential kernel build. Run via lake env python -I -S verification/kernel.py.
Use --reports-only for a static check of the shipped logs (not a rebuild).
"""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
os.chdir(root)
def require(ok, message):
    if not ok:
        raise SystemExit(message)

def verify_manifest():
    entries = Path('SHA256SUMS').read_text(encoding='utf8').splitlines()
    covered = set()
    for line in entries:
        digest,filename = line.split('  ./',1)
        p = Path(filename)
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, 'Mismatch: '+filename)
        covered.add(p)
    require(set(sources) <= covered, 'Lean file missing from hash manifest')
    print('SHA256SUMS verified:',len(entries))

def verify_report(src,report):
    expected = re.findall(r'^#print axioms (\S+)',src,re.M)
    # Optional files issue their checks within namespace Gap.
    expected = [q if "." in q else "Gap."+q for q in expected]
    names = []
    for line in report.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        require(m is not None, 'Unexpected diagnostic: '+line)
        names.append(m[1])
        require(set(m[2].split(', ')) <= {'propext','Quot.sound','Classical.choice'},line)
    require(len(set(names))==len(expected) and expected == names, 'Missing or duplicated axiom report')
    print('Checked',len(names),'axiom reports')

def read(p):
    return p.read_text(encoding='utf8')

main = Path('Gap.lean')
extras = [Path('Optional/Fast.lean'),Path('Optional/Sample.lean')]
mods = sorted(Path('Gap').rglob('*.lean'))
probe = Path('verification/Inspect.lean')
additions = sorted(Path('Extension').rglob('*.lean'))
new = Path('V8.lean')
center = Path('V81.lean')
bridge = Path('V81Bridge.lean')
probe81 = Path('verification/Inspect81.lean')
extraProbe = Path('verification/InspectV8.lean')
proof82 = sorted(Path("Proof82").glob("*.lean"))
entry82 = Path("V82.lean")
inspect82 = Path("verification/Inspect82.lean")
proof83 = sorted(Path("Proof83").glob("*.lean"))
entry83 = Path("V83.lean")
inspect83 = Path("verification/Inspect83.lean")
sources = [*proof83,entry83,inspect83,*proof82,entry82,inspect82,main,*mods,*extras,probe,*additions,new,center,bridge,probe81,extraProbe]
require(len(additions)==15, 'Unexpected extension inventory')
verify_manifest()
for src in sources:
    require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|extern|implemented_by)\b',read(src)),
            'Review source: '+str(src))
require(len(mods)==138 and len(list(Path('Optional').glob('*.lean')))==2,'Unexpected source inventory')
if sys.argv[1:]==['--reports-only']:
    print('STATIC ONLY. Reading existing reports.')
    verify_report(read(main),read(Path('MainCheck.log')))
    verify_report('\n'.join(map(read,extras)),read(Path('ExtraCheck.log')))
    verify_report(read(new),read(Path('logs/v8-axioms.log')))
    verify_report(read(center),read(Path('logs/v81-axioms.log')))
    verify_report(read(bridge),read(Path('logs/v81-bridge.log')))
    verify_report(read(entry82),read(Path("logs/v82-axioms.log")))
    verify_report(read(entry83),read(Path("logs/v83-axioms.log")))
    sys.exit(0)
require(len(sys.argv)==1,'Only --reports-only is supported')
subprocess.run(['lean','--version'],check=True)
with tempfile.TemporaryDirectory(dir=root,prefix='kernel-build-') as tmp:
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([tmp,env.get('LEAN_PATH','')])
    done=set()
    def check(src):
        if src in done:
            return
        for dep in re.findall(r'^import ((?:Gap|Extension|Proof82|Proof83)\.[\w.]+)',read(src),re.M):
            check(Path(*dep.split('.')).with_suffix('.lean'))
        print('Checking',src,flush=True)
        target=Path(tmp)/src.with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        p=subprocess.run(['lean','-s','65536','-j','2','-o',str(target),str(src)],
            env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        report=p.stdout.decode('utf8').replace('\r\n','\n')
        print(report,end='',flush=True)
        require(p.returncode==0 and 'sorryAx' not in report,'Failed: '+str(src))
        if src in [main,new,center,bridge,entry82,entry83,*extras]:
            verify_report(read(src),report)
        done.add(src)
    check(main)
    require(set(mods)<=done,'Module missing from main import graph')
    check(probe)
    check(new)
    check(center)
    check(bridge)
    check(probe81)
    require(set(additions)<=done,'Extension module missing from V8, V81 and V81Bridge import graphs')
    check(extraProbe)
    check(entry82)
    check(inspect82)
    require(set(proof82)<=done, "Missing v8.2 import")
    check(entry83)
    check(inspect83)
    require(set(proof83)<=done, "Missing v8.3 import")
    for src in extras:
        check(src)
print('Kernel rebuild complete.')
