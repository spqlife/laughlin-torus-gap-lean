"""Independent exact test, Python 3.9+. No import of either witness generator.
Kronecker substitution with balanced digits. Each coordinate has coefficient 1-norm
at most 8. An elementary polynomial of degree d>=2 has at most 6 products,
so its norm is <= 32**d. Total degree <=15 gives 2**75 < B/2.
Homogeneity permits z=1 and the exponents (p,j) encode as 16*p+j.
"""
import ast, re
from pathlib import Path
from math import factorial as f, prod
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache

def check(c):
    if not c: raise ValueError("certificate mismatch")

def lean(name, src):
    t = ast.literal_eval(src.split("def "+name+" : Tab :=")[1].split("\n\n")[0].strip())
    check([len(x) for x in t] == list(range(len(t),0,-1)))
    return [[t[min(i,j)][abs(i-j)] for i in range(len(t))] for j in range(len(t))]

def rank(a):
    # Exact symmetric elimination with largest-diagonal pivot
    if not a: return 0
    check(a == list(map(list,zip(*a))))
    p = max(range(len(a)), key=lambda i:a[i][i])
    d = a[p][p]
    if not d:
        check(not any(any(r) for r in a))
        return 0
    check(d>0)
    ids = [i for i in range(len(a)) if i!=p]
    return 1+rank([[a[i][j]-F(a[i][p]*a[p][j],d) for j in ids] for i in ids])

B = 1<<96
def digit(n,i):
    # Round away the lower digits before reading the signed digit.
    return ((n+B**i//2)//B**i+B//2)%B-B//2

def elementary(h,v):
    xs = (h,h,-h+v,-h-v)
    return [sum(map(prod,combinations(xs,k))) for k in (2,3,4)]

def generators(D,h,v):
    e,g,r = elementary(h,v)
    return [e**a*g**b*r**c for a in range(8) for b in range(6)
            for c in range(4) if 2*a+3*b+4*c==D]

def main():
    raw = ast.literal_eval(Path('search/data').read_text(encoding='utf-8').split('=',1)[1].strip())
    src = Path('Gap/Four.lean').read_text(encoding='utf-8')
    scale = 10**14
    eta = tr = 0
    coef = [F(0)]*10
    terms = []
    for t,L in enumerate(raw):
        M = lean(f'aux{t}',Path(f'Gap/Aux{t}.lean').read_text(encoding='utf-8'))
        check([r[:i+1] for i,r in enumerate(M)]==L and rank(M)==len(L))
        idx = [(p,j,p+j-t) for p in range(4) for j in range(7) if 0<=p+j-t<=6]
        check(len(idx)+1==len(L))
        eta += M[0][0]
        tr += M[0][0]
        for x,(p,j,i) in enumerate(idx,1):
            tr += F(M[x][x]*2**p*f(p)*f(j)*f(i),2**t*f(t))
            for m in range(p+j+1):
                poly = (B-1)**m*(2*B+1)**(p+j-m)
                s = 2*M[x][0]*f(t)*digit(poly,t)
                s += sum(M[x][y]*f(q)*f(l)*digit(poly,q)
                         for y,(q,l,k) in enumerate(idx,1) if k==i)
                coef[m] += F(s*digit(poly,p)*f(p)*f(j)*f(i)*2**m,
                             f(t)*2**t*3**(p+j)*f(m)*f(p+j-m))
            for y,(q,l,k) in enumerate(idx,1):
                terms.append((p+j+k,(p,j,k),(q,l,i),
                              F(2*M[x][y]*f(p)*f(j)*f(i)*f(q)*f(l)*f(k),2**t*f(t))))
    nums = re.findall(r'theorem e\d+ : eNum \d+ = (-?\d+)',Path('Gap/Coeff.lean').read_text(encoding='utf-8'))
    check([z*48*3**9*f(9) for z in coef]==list(map(int,nums)))
    check(tr<7*scale and eta==53255151323273)
    print("aux, eta, trace and all ten three-body numerators OK")
    ratios = {m:(x/scale-3*F(-1,2)**m)/(F(15,11)*F(8,11)**m)
              for m,x in enumerate(coef+[0,0]) if m!=1}
    limiting=max(ratios,key=ratios.get)
    check(F(53605,10**6)<ratios[limiting]<F(53606,10**6))
    print("finite three-body maximum required delta", ratios[limiting],"at m =",limiting)
    lo = lambda j: 1-sum(F(36**i,f(i)) for i in range(j+1))*F(60,163)**36
    check(lo(15)>F(999,1000) and lo(30)>F(815,1000))
    check(F(999,1000)*F(815,1000)>F(81,100))
    check(36**2*(1+F(1,10**9))**2 < 2*F(81,100)*801 and 36*6<2*F(81,100)*134)
    for a,b,alpha,beta in [(1801,225,179500,6460),(801,134,190500,7460)]:
        h=1-F(1,10**9)-F(eta,scale)-F(53616,10**6)*F(5001,1000)-F(11*a,10**6)
        q=1-F(1870,1954)-F(53616,10**6)*F(635,1000)-F(11*b,10**6)
        check(h>F(alpha,10**6) and q>F(beta,10**6))
        print("trace bound",a,b,"gives",h,q)
    u,y,z = B**16,B,1
    count = 0
    for D in range(16):
        inputs = generators(D,1,B)
        G = [[digit(n,i) for i in range(D+1)] for n in inputs]
        check(all(not any(r[1::2]) for r in G))
        local = generators(D,2*u-y-z,2*(y-z))
        @lru_cache(None)
        def row(p,j,k):
            c = (2*u+y+z)**(p+j+k-D)
            return [digit(n*c,16*p+j) for n in local]
        actual = lean('four'+str(D),src)
        extra = {0:2048,2:768,3:24,4:16}.get(D,1)
        def weight(r):
            return 2**(2*D+r)*f(r)*f(D-r)*(11*scale//10**6+(187*scale//100 if r==0 else 0))
        mat = [[sum(x*y*weight(r) for r,(x,y) in enumerate(zip(a,b))) for b in G] for a in G]
        for T,left,right,w in terms:
            if T<D: continue
            v = w/(4**(T-D)*f(T-D))
            for i,x in enumerate(row(*left)):
                if x:
                    for j,y0 in enumerate(row(*right)):
                        if y0: mat[i][j] -= x*y0*v
        check([[extra*x for x in a] for a in mat]==actual)
        count += len(G)**2
        print("D",D,"generators",len(G),"rank",rank(actual))
    print("all",count,"ordered entries OK")
if __name__=='__main__': main()
