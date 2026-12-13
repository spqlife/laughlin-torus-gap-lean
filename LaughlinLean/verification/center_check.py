"""Rebuild the center-space proof only, in a temporary project object directory."""
import os, subprocess, tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
with tempfile.TemporaryDirectory(dir='.') as folder:
    build=Path(folder).resolve()
    env=dict(os.environ,LEAN_PATH=str(build)+os.pathsep+os.environ.get('LEAN_PATH',''))
    (build/'Extension').mkdir()
    for target in ['Extension/Factors','Extension/Center','Extension/RelativeCenter','V81']:
        result=subprocess.run(['lean','-j','2','-s','65536','-o',str(build/(target+'.olean')),target+'.lean'],
                 env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(target,result.returncode,flush=True)
        if result.returncode or ('sorry' in result.stdout) or ('warning:' in result.stdout):
            raise SystemExit(result.stdout)
        if target=='V81':
            expected=Path('logs/v81-axioms.log').read_text(encoding='utf8')
            if result.stdout!=expected: raise SystemExit(result.stdout)
    src=Path('Extension/Center.lean').read_text(encoding='utf8')
    a='E (-(2*π : ℂ)*(k+1))'
    if src.count(a)!=1: raise SystemExit('unexpected source')
    bad=build/'WrongSign.lean'
    bad.write_text(src.replace(a,'E ((2*π : ℂ)*(k+1))'),encoding='utf8')
    r=subprocess.run(['lean','-j','2','-s','65536',str(bad)],env=env,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    errors=[s for s in r.stdout.splitlines() if 'error:' in s]
    if not r.returncode or not errors or 'rewrite' not in errors[0]:
        raise SystemExit('Unexpected mutation result '+r.stdout)
    print('Reversed sign rejected:',errors[0].split('WrongSign.lean:')[-1])
    src=Path('Extension/RelativeCenter.lean').read_text(encoding='utf8')
    if src.count('A (z+l.sum)')!=1: raise SystemExit('unexpected relative source')
    bad=build/'WrongTotal.lean'
    bad.write_text(src.replace('A (z+l.sum)','A (z-l.sum)'),encoding='utf8')
    r=subprocess.run(['lean','-j','2','-s','65536',str(bad)],env=env,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    errors=[s for s in r.stdout.splitlines() if 'error:' in s]
    if not r.returncode or not errors or not any(t in errors[0] for t in ['rewrite','unsolved goals']):
        raise SystemExit('Unexpected mutation result '+r.stdout)
    print('Wrong total rejected:',errors[0].split('WrongTotal.lean:')[-1])
