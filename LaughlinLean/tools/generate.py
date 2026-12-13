"""Export explicit fraction-free witnesses. Only Lean's proofs determine acceptance."""
from pathlib import Path
import math
import audit
from fractions import Fraction as F

from contextlib import redirect_stdout
import io
def collect():
    # Keep a copy of the comparison blocks before the independent auditor checks them.
    out=[]
    with redirect_stdout(io.StringIO()): audit.main(out)
    return out[0],out[1:]

def emit(m,name):
    n=len(m)
    out=[]; proofs=[]
    d=1
    while len(m)>0:
        a=m[0][0]
        if a==0:
            assert all(y==0 for y in m[0])
        assert a>=0
        idx=n-len(m)
        stage=name if not idx else name+'s'+str(idx)
        ns=name+'s'+str(idx+1)
        body=',\n  '.join(str(v[i:]).replace(' ','') for i,v in enumerate(m))
        out.append(f'def {stage} : Tab :=\n  [{body}]')
        if a==0:
            proofs.append(f'theorem {stage}_psd : Nonneg {stage} := by\n  intro x; have h := {ns}_psd (shift x); simpa only [{stage}, form, dot, zero_mul, mul_zero, Int.cast_zero, zero_add, add_zero, {ns}] using h')
            m=[v[1:] for v in m[1:]]
            continue
        proofs.append(f'theorem {stage}_psd : Nonneg {stage} :=\n  valid_sound (d := {d}) (by decide +kernel) {ns}_psd')
        assert all(m[i][j]==m[j][i] for i in range(len(m)) for j in range(len(m)))
        nxt=[]
        for i in range(1,len(m)):
            v=[]
            for j in range(1,len(m)):
                z,r=divmod(a*m[i][j]-m[i][0]*m[0][j],d)
                assert not r
                v.append(z)
            nxt.append(v)
        d=a;m=nxt
    if n==len(m):ns=name
    out.append(f'def {ns} : Tab := '+str([v[i:] for i,v in enumerate(m)]))
    out.append(f'theorem {ns}_psd : Nonneg {ns} := by intro x; simp [{ns}, form]')
    return '\n\n'.join(out+proofs[::-1])
def module(name,blocks):
    s='import Gap.Schur\nnamespace Gap\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n'
    for m,b in blocks:
        s+='\n'+emit(m,b)+'\n'
    s+=f'\ntheorem {name}_check : '+' ∧ '.join('Nonneg '+b for m,b in blocks)+' :=\n  '
    s+=('⟨'+', '.join(b+'_psd' for m,b in blocks)+'⟩' if len(blocks)>1 else blocks[0][1]+'_psd')+f'\n#print axioms {name}_check\nend Gap\n'
    Path('Gap/'+name+'.lean').write_text(s)
if __name__=='__main__':
    for t,L in enumerate(audit.DATA):
        m=[[L[max(i,j)][min(i,j)] for i in range(len(L))] for j in range(len(L))]
        module('Aux'+str(t),[(m,'aux'+str(t))])
    e,ms=collect()
    ps=[]
    for D,m in enumerate(ms):
        c=math.lcm(*(v.denominator for row in m for v in row))
        b=[[int(v*c) for v in row] for row in m]
        print(D,c,len(m))
        ps.append((b,'four'+str(D)))
    module('Four',ps)
