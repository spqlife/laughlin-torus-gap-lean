"""Numerical cross-check of (3),(4) on an actual twisted torus, no use of SDP data."""
import numpy as np
from math import factorial as f, sqrt,pi,comb
from functools import lru_cache
from itertools import product
@lru_cache(None)
def poly3(m,t):
    d={(0,0):1}
    for a,b in [(1,-sqrt(2))]*m+[(sqrt(2),1)]*(t-m):
        h={}
        for (i,j),v in d.items():
            h[i+1,j]=h.get((i+1,j),0)+v*a/sqrt(3)
            h[i,j+1]=h.get((i,j+1),0)+v*b/sqrt(3)
        d=h
    return np.array([d[p,t-p]*sqrt(f(p)*f(t-p)/(f(m)*f(t-m))) for p in range(t+1)])
@lru_cache(None)
def poly4(d,r,t):
    a={(0,0,0):1.}
    for vec in [(1/sqrt(2),-.5,-.5)]*(d-r)+[(0,1/sqrt(2),-1/sqrt(2))]*r+[(1/sqrt(2),.5,.5)]*(t-d):
        h={}
        for idx,v in a.items():
            for l,c in enumerate(vec):
                j=list(idx);j[l]+=1;j=tuple(j)
                h[j]=h.get(j,0)+v*c
        a=h
    return {idx:val*sqrt(f(idx[0])*f(idx[1])*f(idx[2])/(f(d-r)*f(r)*f(t-d))) for idx,val in a.items()}
def run(M,G,diagnostic_only=False):
    P=sqrt(pi*M)
    z=(np.arange(G)+.2718)/G*P
    z=(z[:,None]+1j*z[None,:]).ravel()
    rng=np.random.default_rng(14002)
    K=5
    modes=rng.normal(size=(2,K,M))
    modes=modes[0]+1j*modes[1];modes/=np.linalg.norm(modes,axis=1)[:,None]
    weights=rng.normal(size=K)+1j*rng.normal(size=K)
    weights/=np.linalg.norm(weights)
    # Holomorphic Landau orbitals exp(z^2/2 + ikz - k^2/4).
    # Build the Taylor jet by recurrence for exp(i(2y+k)u + u^2/2).
    v=np.zeros((16,K,len(z)),complex)
    for l in range(-3*M,3*M):
        k=(2*pi*l+0.74)/P
        u=np.exp(1j*z.real*(z.imag+k)-(z.imag+k/2)**2-1j*1.2*(l//M))*(2/M)**.25
        a=1j*(2*z.imag+k)
        prev=np.zeros_like(u)
        for m in range(16):
            v[m]+=modes[:,l%M,None]*u
            prev,u=u,(a*u+sqrt(m)*prev)/sqrt(m+1)
    scale=M/len(z)
    assert np.max(abs(scale*v[0]@v[0].conj().T-modes@modes.conj().T))<1.e-10
    B=np.array([sum(v[i]*v[p-i]*sqrt(comb(p,i)/2**(p+1)) for i in range(p+1)) for p in range(16)])
    # Compute raw anchored products on the superposition of four-particle condensates.
    def three(p,j):
        return (modes.T@(weights[:,None]*B[p]*v[j])).ravel()*sqrt(24)
    def four(p,j,k):
        return (weights@(B[p]*v[j]*v[k]))*sqrt(24)
    # Relative components from centered substitutions in the local orbitals.
    # f_m takes the displacements (R/sqrt6, R/sqrt6,-2R/sqrt6).
    x=[]
    for m in range(10):
        w=sum(three(p,m-p)*sqrt(2*comb(m,p))*(1/sqrt(3))**p*(-sqrt(2/3))**(m-p) for p in range(m+1))
        x.append(scale*np.vdot(w,w).real)
    # R/2,R/2,-R/2+L/sqrt2,-R/2-L/sqrt2.
    z4=[]
    for d in range(16):
        partials=np.zeros((d+1,len(z)),complex)
        for p in range(d+1):
            for j in range(d-p+1):
                k=d-p-j
                value=four(p,j,k)*sqrt(2/(f(p)*f(j)*f(k)))*2**(-p/2)
                co=np.convolve([comb(j,i)*(-.5)**(j-i)*2**(-i/2) for i in range(j+1)],
                               [comb(k,i)*(-.5)**(k-i)*2**(-i/2)*(-1)**i for i in range(k+1)])
                partials[:len(co)]+=co[:,None]*value
        raw=np.array([partials[r]*sqrt(f(r)*f(d-r)) for r in range(0,d+1,2)])
        z4.append(scale*(raw.conj()@raw.T))
    errs=[]
    for t in range(10):
        raw=np.array([three(p,t-p) for p in range(t+1)])
        pred=sum(x[m]*np.outer(poly3(m,t),poly3(m,t)) for m in range(t+1))
        errs.append(np.max(abs(2*scale*(raw.conj()@raw.T)-pred)))
    print('M, grid, max abs (3), X1:', M,G,max(errs),x[1])
    if not diagnostic_only and max(errs)>=1.e-10: raise ArithmeticError("quadrature or identity check failed")
    errs=[]
    for t in range(16):
        idx=[(p,j,t-p-j) for p in range(4) for j in range(7) if 0<=t-p-j<=6]
        raw=np.array([four(*a) for a in idx])
        pred=0
        for d in range(t+1):
            mat=np.array([[poly4(d,r,t).get(a,0.) for a in idx] for r in range(0,d+1,2)])
            pred+=mat.T@z4[d]@mat
        errs.append(np.max(abs(2*scale*(raw.conj()@raw.T)-pred)))
    print('max abs (4), magnitude, off-diagonal imaginary part:',max(errs),max(np.max(abs(x)) for x in z4),max(np.max(abs(x.imag)) for x in z4))
    if not diagnostic_only and max(errs)>=1.e-10: raise ArithmeticError("quadrature or identity check failed")
if __name__=='__main__':
    run(8,32,diagnostic_only=True)
    run(8,52)
    run(32,96)
