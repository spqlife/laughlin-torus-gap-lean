"""Run after check.sh in the same Lake environment. Never change the project files."""
from pathlib import Path
import os, subprocess, tempfile, re
root=Path(__file__).resolve().parents[1]
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([env.get('GAP_BUILD',str(root/'local-build')),env.get('LEAN_PATH','')])
cases=[
    ('Equivalence',' = 2 * unorderedForm h n (toWave h (n+2) x) := by',
      ' = 1 * unorderedForm h n (toWave h (n+2) x) := by','drop ordered factor'),
    ('Factors','def c := (1 + I)/2','def c := (1 + I)/3','wrong half-period'),
    ('Magnetic','E (M*A z) * F z','E (-(M*A z)) * F z','reverse vertical exponent'),
    ('States','obtain ⟨y,hy⟩ := realize h he hm R_law','obtain ⟨y,hy⟩ := realize h he hm C_law','duplicate center'),
]
with tempfile.TemporaryDirectory(dir=root) as d:
    p=Path(d)/'Test.lean'
    def run(s):
        p.write_text(s,encoding='utf8')
        r=subprocess.run(['lean','-s','65536','-j','2',str(p)],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        return r.returncode,r.stdout.decode()
    for mod,a,b,name in cases:
        s=(root/'Extension'/(mod+'.lean')).read_text(encoding='utf8')
        if s.count(a)!=1: raise RuntimeError('ambiguous mutation '+name)
        rc,report=run(s)
        if rc or 'sorryAx' in report: raise RuntimeError(report)
        rc,report=run(s.replace(a,b))
        errors=[x for x in report.splitlines() if 'error:' in x]
        if not rc or not errors or any(x in report for x in ['timeout','unknown module','object file','stack overflow','unknown identifier']):
            raise RuntimeError(name+'\n'+report)
        print(name,'original accepted, mutation rejected:',errors[0].split('Test.lean:')[-1],flush=True)
