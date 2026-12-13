"""Independent contact reconstruction. Python 3.10+, numpy/scipy/mpmath.
This is a finite numerical diagnostic, with all BLAS thread counts set by caller.
Run from the project root with OPENBLAS_NUM_THREADS=1 python verification/contact_stress.py.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement as cmb, combinations, permutations
from math import pi, exp, sqrt, factorial, prod, comb
import numpy as np
from scipy.sparse import coo_matrix
import mpmath as mp

def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def orbital(M, v, charge=1):
    # v = z / p, physical cell [-1/2,1/2)^2
    p = sqrt(pi*M)
    x = p*np.asarray(v).real[...,None]
    y = p*np.asarray(v).imag[...,None]
    a = np.arange(M*charge)
    def term(t):
        r = p*t/M
        return np.exp(-charge*(y+r/charge)**2+1j*x*(charge*y+2*r))
    return (2*charge/M)**.25*sum(term(a+k*charge*M) for k in range(-4,5))

@lru_cache(None)
def coeff(M, s, i):
    return M**(-.25)*sum(exp(-2*pi/M*(i+k*M-s/2)**2) for k in range(-4,5))

def product_test(M):
    rng = np.random.default_rng(817+M)
    v = (rng.random(31)-.5) + 1j*(rng.random(31)-.5)
    A, D = orbital(M,v), orbital(M,v,2)
    err = bad = 0
    for i,j in cmb(range(M),2):
        s = (i+j)%M
        a,b = (D[:,k]*coeff(M,k,i) for k in (s,s+M))
        t = A[:,i]*A[:,j]
        err = max(err,np.max(abs(t-a-b)))
        bad = max(bad,np.max(abs(t-a)))
    check(err<1e-12 and bad>.01,'doubled charge or missing residue')
    print('product',M,'error %.3g, drop second residue %.3g'%(err,bad))

@lru_cache(None)
def sectors(M,n):
    out = defaultdict(list)
    for w in cmb(range(M),n): out[sum(w)%M].append(w)
    return out

def B(M,n,k,mutate=''):
    # Keys are remaining Fock word and total pair momentum modulo 2M.
    rows = {}
    I,J,A = [],[],[]
    words = sectors(M,n)[k]
    for col,w in enumerate(words):
        c = Counter(w)
        for i,j in cmb(c,2):
            if i==j and c[i]<2: continue
            rest = list(w)
            rest.remove(i)
            rest.remove(j)
            factor = sqrt(c[i]*(c[j]-(i==j)))
            if i!=j and mutate!='unordered': factor *= 2
            for s in [(i+j)%M,(i+j)%M+M]:
                if mutate=='drop' and s>=M: continue
                row = rows.setdefault((tuple(rest),s),len(rows))
                I.append(row); J.append(col); A.append(factor*coeff(M,s,i))
    return coo_matrix((A,(I,J)),shape=(len(rows),len(words))).tocsr(), rows

def spectrum(M,n,mutate=''):
    zero=[]; low=[]; near=[]; dims=0
    for k in range(M):
        b,_ = B(M,n,k,mutate)
        a = (b.T@b).toarray()
        d = np.linalg.eigvalsh(a)
        dims+=len(d)
        check(d[0]>-1e-10,'negative spectrum')
        zero.extend([k]*np.count_nonzero(d<1e-9))
        near.extend(abs(d[d<1e-9]))
        low.append(min(d[d>=1e-9],default=np.inf))
    check(dims==comb(n+M-1,n),'lost basis vector')
    print('M=%d N=%d dim=%d %s below1e-9=%d max|zero|=%.2g min+=%.12g'%(M,n,dims,mutate,
        len(zero),max(near,default=0),min(low)))
    if not mutate:
        if M==2*n: check(zero==[0,n],'wrong momenta')
        if M<2*n: check(not zero,'unexpected high-density zero')
        if M>2*n: check(len(zero)==M*comb(M-n,n)//(M-n),'wrong quasihole count')
    return zero

def direct():
    # Independent N=3 permutation sum in real space, full complex matrix, M=6.
    M,n,k = 6,3,0
    b,_ = B(M,n,k)
    words = sectors(M,n)[k]
    for L in [6,23,37]:
        g = (np.arange(L)+.37)/L-.5
        v = (g[:,None]+1j*g).ravel()
        A = orbital(M,v)
        F = []
        for w in words:
            orbit = set(permutations(w))
            # z,z,w'. Integrate spectator w' by one-body orthogonality.
            f = np.zeros((len(A),M),complex)
            for i,j,t in orbit: f[:,t] += A[:,i]*A[:,j]
            F.append(f.ravel()/sqrt(len(orbit)))
        P = np.asarray(F).T
        H = n*(n-1)*M/len(v)*(P.conj().T@P)
        R = (b.T@b).toarray()
        err = np.max(abs(H-R))
        print('permutation vs pair, grid',L,'error %.3g, half %.3g'%(err,np.max(abs(H/2-R))))
        check((err>1e-4 if L==6 else err<1e-11) and np.max(abs(H/2-R))>.1,'alias/factor')

def large_sector():
    # Genuine v7 range. Check a compressed quadratic inequality on random vectors
    # without forming the huge many-body Hamiltonian. Also sample H^2/H on range(H).
    M,n,k = 32,5,11
    b,rows=B(M,n,k)
    rng=np.random.default_rng(101)
    mats={}
    for s in range(2*M):
        j=(k-s)%M
        if j not in mats: mats[j]=B(M,n-2,j)[0]
    X=rng.normal(size=(b.shape[1],18))+1j*rng.normal(size=(b.shape[1],18))
    X/=np.linalg.norm(X,axis=0)
    V=b@X
    H=b.T@V
    Q=np.zeros((18,18),complex)
    for s in range(2*M):
        j=(k-s)%M
        R=V[[rows[(w,s)] for w in sectors(M,n-2)[j]]]
        T=mats[j]@R
        Q+=T.conj().T@T
    HH=H.conj().T@H
    E=V.conj().T@V
    margin=np.linalg.eigvalsh(HH-.1905*E-.00746*Q)[0]
    check(margin>0 and np.linalg.eigvalsh(HH-10*E-.00746*Q)[0]<0,'random compression')
    # Full block on range is ill-conditioned near zero. Test a polynomial filter
    # b.T (I-b b.T / L)^t on a seed and track nonzero Rayleigh quotients.
    from scipy.sparse.linalg import eigsh
    upper=1.02*eigsh(b.T@b,k=1,which='LA',return_eigenvectors=False,v0=X[:,0].real)[0]
    y=b.T@rng.normal(size=b.shape[0])
    vals=[]
    for t in range(401):
        y/=np.linalg.norm(y)
        z=b@y
        if t in (0,50,200,400): vals.append(float(z@z))
        y-=b.T@z/upper
    check(min(vals)>.1905,'filtered sample')
    print('v7 M32 N5 k11 B shape',b.shape,'min compressed margin %.6g'%margin,
          'filtered quotients',[round(u,8) for u in vals])

def two_states(n):
    mp.mp.dps=80
    M=2*n
    ii=mp.j; pi0=mp.pi
    q=mp.exp(-pi0)
    pts=[mp.mpc(mp.mpf(j)/n-mp.mpf('.42'),mp.sin(j*7+2)/8) for j in range(n)]
    def cm(t,a):
        return mp.jtheta(3 if a==0 else 2,2*pi0*t,q*q)
    def value(v,a,power=2):
        return cm(sum(v),a)*mp.fprod(mp.jtheta(1,pi0*(z-w),q)**power for z,w in combinations(v,2))
    base=[value(pts,a) for a in (0,1)]
    def moved(t):return [pts[0]+t]+pts[1:]
    vert=mp.exp(pi0*M-2*pi0*ii*M*pts[0])
    err=max(abs(value(moved(t),a)/base[a]/r-1) for t,r in [(1,1),(ii,vert)] for a in (0,1))
    swapped=[pts[1],pts[0]]+pts[2:]
    err=max(err,max(abs(value(swapped,a)/base[a]-1) for a in (0,1)))
    col=[pts[1]]+pts[1:]
    collision=max(abs(value(col,a)/base[a]) for a in (0,1))
    r=mp.mpf('1e-16')
    def split(d):return [pts[1]+d,pts[1]-d]+pts[2:]
    scale=value(split(2*r),0)/value(split(r),0)
    shifted=[z+mp.mpf('.5')/n for z in pts]
    det=abs(base[0]*value(shifted,1)-base[1]*value(shifted,0))
    ratio=det/abs(base[0]*base[1])
    wrong=abs(value(swapped,0,1)/value(pts,0,1)-1)
    check(err<mp.mpf('1e-65') and collision<mp.mpf('1e-120') and abs(scale-4)<mp.mpf('1e-25')
        and abs(ratio-2)<mp.mpf('1e-65') and wrong>1,'zero-state diagnostic')
    print('N',n,'boundary/swap %.3g collision %.3g |ratio-4| %.3g det ratio %.6g wrong swap %.3g'%(
        err,collision,abs(scale-4),ratio,wrong))

if __name__=='__main__':
    for M in (4,10,32,34,48): product_test(M)
    direct()
    for n in range(2,7): spectrum(2*n,n)
    for M in (7,9): spectrum(M,4)
    check(len(spectrum(8,4,'drop'))>2,'missing residue not detected')
    check(len(spectrum(8,4,'unordered'))!=2,'incorrect multiplicity not detected')
    for n in (2,3,16,17,24): two_states(n)
    large_sector()
    print('PASS. Numerical diagnostics only.')
