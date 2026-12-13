"""Negative proof tests. Run after building V83. Never edits the project."""
import os,re,subprocess,tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
cases = [
 ('sign','Covariant','-2 * ii * f z := by','2 * ii * f z := by','theorem commutator','lemma cov_lower'),
 ('energy','Covariant','2 * f z - lap f z := by','3 * f z - lap f z := by','theorem factorization','lemma section_smooth'),
 ('pair_count','Tile','((k:ℝ)^2)^(n+1) * contactD','((k:ℝ)^2)^(n+2) * contactD','theorem tile_contact','end\nend Gap'),
 ('scale','Uniform','((π/4/(g/b^2):ℝ):ℂ) * e ∈','((π/2/(g/b^2):ℝ):ℂ) * e ∈','theorem cover_iff','def smallSet')]
with tempfile.TemporaryDirectory(dir='.') as tmp:
 for tag,src,a,b,begin,end in cases:
  text=Path('Proof83',src+'.lean').read_text(encoding='utf8')
  if text.count(a)!=1: raise SystemExit('Wrong mutation site: '+tag)
  path=Path(tmp)/(tag+'.lean')
  first=text[:text.index(begin)].count('\n')+1
  last=text[:text.index(end,text.index(begin))].count('\n')+1
  for negative in (False,True):
   path.write_text(text.replace(a,b) if negative else text,encoding='utf8')
   run=subprocess.run(['lean','-j2','-s','65536',str(path)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
   log=run.stdout.decode('utf8')
   if not negative:
    if run.returncode: raise SystemExit('Baseline failed '+log)
    continue
   errors=re.findall(r':(\d+):\d+: error: ([^\n]+)',log)
   if not run.returncode or not errors or not first<=int(errors[0][0])<last or 'timeout' in log:
    raise SystemExit('Unexpected test output: '+log)
   print(tag,src,errors[0][0],'original OK, mutation rejected:',errors[0][1],flush=True)
print('All four negative tests passed.')
