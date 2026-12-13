"""Exact channel checks and independent floating-point diagnostics for theta orbitals."""
from math import comb, factorial, pi, sqrt, exp
from cmath import exp as cexp
from itertools import product, combinations
from functools import lru_cache

@lru_cache(None)
def binom(t, m, p):
    return sum((-1)**(m-k)*comb(m,k)*comb(t-m,p-k) for k in range(min(m,p)+1))

def trace():
    total=bad=0
    for t in range(31):
        u=range(t+1)
        fact=[factorial(p)*factorial(t-p) for p in u]
        for m,n in product(u,repeat=2):
            vals=[binom(t,m,p)*binom(t,n,p) for p in u]
            expected=2**t*fact[m]*(m==n)
            assert sum(v*f for v,f in zip(vals,fact))==expected
            total+=1
            bad+=sum(vals)!=expected
    assert bad
    print('bin row products',total,'mismatches without factorial weights',bad)

def phi():
    # Use the actual four coordinates and elementary symmetric functions for the reference.
    trials=errors=0
    for d in range(16):
        for a,b,c in product(range(d//2+1),range(d//3+1),range(d//4+1)):
            if 2*a+3*b+4*c!=d:
                continue
            def g(r):
                return sum((-1)**(a+r-l)*2**(a-l+b)*comb(a,l)*comb(c,r-b-l)
                    for l in range(min(a,r-b)+1))
            for t in range(d,16):
                coeff={}
                for p in range(t+1):
                    for j in range(t-p+1):
                        k=t-p-j
                        coeff[p,j,k]=sum(g(r)*2**(p+2*r)*binom(t-2*r,d-2*r,p)*binom(j+k,2*r,j)
                            for r in range(min(d,j+k)//2+1))
                for u,y,z in [(2,-3,1),(-1,3,4),(0,2,-2),(3,1,1),(1,-2,0)]:
                    h,v=2*u-y-z,2*(y-z)
                    points=(h,h,-h+v,-h-v)
                    e2=sum(x*y1 for x,y1 in combinations(points,2))
                    e3=sum(x*y1*z1 for x,y1,z1 in combinations(points,3))
                    e4=points[0]*points[1]*points[2]*points[3]
                    expected=e2**a*e3**b*e4**c*(2*u+y+z)**(t-d)
                    assert sum(val*u**p*y**j*z**k for (p,j,k),val in coeff.items())==expected
                    errors+=sum(val*y**p*u**j*z**k for (p,j,k),val in coeff.items())!=expected
                    trials+=1
    assert errors
    print('phi evaluations',trials,'mismatches exchanging pair and single slots',errors)

def orbit(m,z):
    p=sqrt(pi*m)
    # Real Gaussian form, grouped by residue after evaluation.
    out=[0j]*m
    for k in range(-3*m,3*m+1):
        s=k*p/m
        out[k%m]+=exp(-(z.imag+s)**2)*cexp(1j*z.real*(z.imag+2*s))
    return [v*(2/m)**0.25 for v in out]

def theta(m):
    p=sqrt(pi*m)
    err=unphased=0
    for a,b in [(-.492,.481),(.08,-.42),(.21,.32)]:
        z=p*complex(a,b)
        v=orbit(m,z)
        for j,k in [(0,-1),(1,1),(-1,0)]:
            s=p*complex(j,k)
            w=orbit(m,z+s)
            phase=cexp(1j*(z*s.conjugate()).imag)
            err=max(err,max(abs(x*phase-y) for x,y in zip(v,w)))
            unphased=max(unphased,max(abs(x-y) for x,y in zip(v,w)))
    assert err<1e-11 and unphased>.3
    # Independently integrate on a periodic grid, test every diagonal and selected off-diagonals.
    tests=[(i,i) for i in range(m)]+[(0,1),(0,m-1),(m//2,m//2-1),(m//2,m//2+1)]
    acc=[0j]*len(tests)
    nx,ny=2*m+1,64
    for i,j in product(range(nx),range(ny)):
        u=orbit(m,p*complex((i+.5)/nx-.5,(j+.5)/ny-.5))
        for b,(s,t) in enumerate(tests):
            acc[b]+=u[s]*u[t].conjugate()
    gram=max(abs(v*m/(nx*ny)-(s==t)) for v,(s,t) in zip(acc,tests))
    assert gram<1e-11
    assert abs(acc[0]*m*pi/(nx*ny)-1)>2
    print('M',m,'translation residual',err,'without phase',unphased,'sample Gram error',gram)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    trace()
    phi()
    for m in (32,34,48): theta(m)

