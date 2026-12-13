"""Independent exact stress test of the placement of conjugations and factors.
Represent |v> by a monomial with squared norm prod(v_i!). Annihilation
differentiates and creation multiplies. Every scalar is a Gaussian integer.
No use of the Lean tables or a floating-point linear algebra library.
"""
from itertools import product
from math import factorial, prod
from random import Random

zero = (0,0)
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def times(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(k,a): return (k*a[0], k*a[1])
def bar(a): return (a[0],-a[1])
def total(values):
    out=zero
    for a in values: out=plus(out,a)
    return out

def form(x,y):
    return total(scale(prod(map(factorial,v)),times(bar(c),y.get(v,zero))) for v,c in x.items())
def square(x):
    r,t=form(x,x)
    if t or r<0: raise ArithmeticError('invalid norm')
    return r

def combine(terms):
    out={}
    for z,x in terms:
        for v,c in x.items():
            out[v]=plus(out.get(v,zero),times(z,c))
    return {v:c for v,c in out.items() if c!=zero}

def act(z,x,up=False):
    out={}
    for v,c in x.items():
        for i,a in enumerate(z):
            if not up and not v[i]: continue
            w=list(v)
            w[i] += 1 if up else -1
            w=tuple(w)
            s=bar(a) if up else scale(v[i],a)
            out[w]=plus(out.get(w,zero),times(s,c))
    return {v:c for v,c in out.items() if c!=zero}

def pair(z,x): return act(z,act(z,x))
def vertex(z,x): return act(z,act(z,pair(z,x),True),True)
def kernel(z,w): return total(times(a,bar(b)) for a,b in zip(z,w))
def check(b):
    if not b: raise AssertionError('exact identity failed')

def main():
    rng=Random(1729)
    orbitals=3
    def sample(): return (rng.randrange(-3,4),rng.randrange(-3,4))
    tests=flips=bad4=bad2=0
    for n in range(7):
        for _ in range(4):
            x={v:sample() for v in product(range(n+1),repeat=orbitals) if sum(v)==n}
            zset=[[sample() for i in range(orbitals)] for j in range(3)]
            weights=[1,2,-3]  # even signed weights work in the finite identity
            normal=0
            for i,z in enumerate(zset):
                k=kernel(z,z)[0]
                check(2*k*square(act(z,x)) <= 2*k*k*square(x)+square(pair(z,x)))
                for j,w in enumerate(zset):
                    tests+=1
                    h=kernel(z,w)
                    y=act(z,act(w,x))
                    check(y==act(w,act(z,x)))
                    check(act(z,act(w,x,True)) ==
                          combine([((1,0),act(w,act(z,x),True)),(h,x)]))
                    normal+=weights[i]*weights[j]*square(y)
                    raw=form(vertex(z,x),vertex(w,x))
                    direct=(square(pair(w,pair(z,x))),0)
                    s=form(act(w,pair(z,x)),act(z,pair(w,x)))
                    d=form(pair(z,x),pair(w,x))
                    def recon(c,A=4,B=2):
                        return total([direct,scale(A,times(c,s)),scale(B,times(times(c,c),d))])
                    check(raw==recon(h))
                    flips+=raw!=recon(bar(h))
                    bad4+=raw!=recon(h,A=2)
                    bad2+=raw!=recon(h,B=1)
            W=combine([((t,0),act(z,act(z,x),True)) for t,z in zip(weights,zset)])
            correction=sum(square(combine([(scale(t,bar(z[l])),act(z,x))
                for t,z in zip(weights,zset)])) for l in range(orbitals))
            check(square(W)==normal+correction)
    check(min(flips,bad4,bad2)>0)
    print("Gaussian integer checks passed for particle numbers 0..6")
    print("28 states, 84 occupation bounds, 28 signed normal-order identities")
    print(tests,"ordered mode pairs: exact CCR, commutation and complex contact-square formula")
    print("rejections with conjugated kernel:",flips)
    print("rejections with single coefficient changed from 4 to 2:",bad4)
    print("rejections with double coefficient changed from 2 to 1:",bad2)
if __name__=='__main__': main()
