"""Stress the R,C formula in the Lean files at intersections of diagonals.
Uses mpmath for numerical diagnosis only. The quotient test uses explicit
states, so it cannot establish that EVERY zero mode admits division."""
import mpmath as m
from itertools import combinations

m.mp.dps=105
I=m.j
q=m.exp(-m.pi)
c=(1+I)/2
def R(t):
    return m.jtheta(3,m.pi*(c+t),q)*m.jtheta(3,m.pi*(c-t),q)
def C(t):
    return m.jtheta(3,2*m.pi*t,q*q)
def cross(v,pair):
    return m.fprod(pair(x-y) for x,y in combinations(v,2))
def J(v):
    return cross(v,R)
def J1(v):
    return cross(v,lambda t:m.jtheta(1,m.pi*t,q)**2)
def points(N,S):
    a=[m.mpc(k,m.sin(2*k+1)/3)/(N+1) for k in range(N)]
    return [z+(S-sum(a))/N for z in a]
def demand(b):
    if not b: raise ArithmeticError('failed collision diagnostic')
def probe(N):
    a=points(N,0)
    b=points(N,c)
    r=J(a)
    demand(abs(r)>0 and abs(J(b)/r-1)<m.mpf('1e-90'))
    mat=[[f(sum(v))*J(v)/r for f in [C,R]] for v in [a,b]]
    e=abs(m.det(mat)/(C(0)*R(c))-1)
    demand(e<m.mpf('1e-90'))
    h=m.mpf('1e-14')
    t=m.mpc('.112','.203')
    def v(step):
        return [t-step,t,t+step]+a[3:]
    # Three colliding pairs give degree six. Symmetric splitting removes the linear error.
    g=v(h)
    law=abs(J(v(2*h))/J(g)-64)
    demand(law<m.mpf('1e-21'))
    def shift(v):
        return [v[0]+I,v[1]-I]+v[2:]
    # Work near a simultaneous lattice collision, with the same total sum.
    w=shift(g)
    ratio=abs((J(w)/J1(w))/(J(g)/J1(g))-1)
    demand(ratio<m.mpf('1e-78'))
    # Negative control. A simple pole survives if the square is missing on one pair.
    broken=lambda v:J(v)/m.jtheta(1,m.pi*(v[0]-v[1]),q)
    bad=abs(broken(v(2*h))/broken(g)-32)
    demand(bad<m.mpf('1e-21'))
    print('N',N,'det error',m.nstr(e,5),'triple |ratio-64|',m.nstr(law,5),
          'translated quotient error',m.nstr(ratio,5),'defective |ratio-32|',m.nstr(bad,5),flush=True)
for N in [3,16,17,24]: probe(N)
print('PASS. Numerical diagnostics only.')
