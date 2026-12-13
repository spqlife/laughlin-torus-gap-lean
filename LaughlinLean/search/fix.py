import numpy as np,cvxpy as cp,math,sys,time
from math import comb,sqrt,factorial as fac
from functools import lru_cache
@lru_cache(None)
def s(z,T,p,a=1,b=2):
 if z<0 or z>T or p<0 or p>T:return 0
 return sqrt(fac(p)*fac(T-p)/fac(z)/fac(T-z)/(a+b)**T)*sum((-1)**(z-i)*comb(z,i)*comb(T-z,p-i)*a**((T-z-p+2*i)/2)*b**((z+p-2*i)/2) for i in range(max(0,p+z-T),min(p,z)+1))
@lru_cache(None)
def S(D,p,j,k):
 T=p+j+k
 return np.array([sqrt(2)*s(r,j+k,j,1,1)*s(D-r,T-r,p,1,1) for r in range(0,D+1,2)])
def g(D):
 from collections import defaultdict
 rows=defaultdict(lambda:np.zeros(D//2+1))
 for p in range(D+1):
  for j in range(D-p+1):
   k=D-p-j
   for i in range(p+1):
    inds=tuple(sorted((i,p-i,j,k)))
    rows[inds]+=sqrt(comb(p,i)/2**p)*S(D,p,j,k)
 u,sv,v=np.linalg.svd(list(rows.values()),full_matrices=False)
 return v[sv>1e-8].T
def solve(K,J,I,T,allow=0,q=.8):
 L=K+J
 M=L+I
 con=[];ee=0;eta=0;X=[]
 G=[g(d) for d in range(M+1)]
 E=[0]*(M+1)
 for t in range(T+1):
  inds=[(p,j,p+j-t) for p in range(K+1) for j in range(J+1) if 0<=p+j-t<=I]
  n=len(inds)+1
  A=cp.Variable((n,n),symmetric=True)
  X.append(A)
  con.append(A>>0)
  eta+=A[0,0]
  U=np.zeros((L+1,n,n));V=[np.zeros((h.shape[1],h.shape[1],n,n)) for h in G]
  for x,(p,j,i) in enumerate(inds,1):
   for m in range(p+j+1):
    U[m,0,x]=U[m,x,0]=s(m,p+j,t)*s(m,p+j,p)
   for y,(b,l,k) in enumerate(inds,1):
    if i==k:
     for m in range(p+j+1):
      U[m,x,y]=s(m,p+j,p)*s(m,p+j,b)
    for d in range(p+j+k+1):
     V[d][:,:,x,y]=np.outer(S(d,p,j,k)@G[d],S(d,b,l,i)@G[d])
  ee+=U.reshape(L+1,-1)@cp.vec(A,order='C')
  for d,h in enumerate(G):
   if V[d].any(): E[d]+=cp.reshape(V[d].reshape(-1,n*n)@cp.vec(A,order='C'),(h.shape[1],)*2,order='C')
 eps=cp.Variable(M+1,nonneg=True)
 for d,h in enumerate(G):
  if h.shape[1]:con.append(1.86*np.outer(h[0],h[0])-E[d]+eps[d]*np.eye(h.shape[1])>>0)
 D=cp.Variable(nonneg=True)
 for m in range(L+1):
  if m!=1:con.append(ee[m]-D*3/(3-q)*(2*q/(3-q))**m <=3*(-.5)**m)
 m=L+1+L%2
 con.append(D*3/(3-q)*(2*q/(3-q))**m>=3*.5**m)
 con.append(eps==0.00001)
 obj=eta+D/(1-q)+.000001*sum(cp.trace(a) for a in X)
 prob=cp.Problem(cp.Minimize(obj),con)
 print('starting',L,M,flush=True)
 try:prob.solve(solver='CLARABEL',tol_gap_abs=1e-7,tol_gap_rel=1e-7,tol_feas=1e-8)
 except:prob.solve(solver='SCS',eps=1e-5,max_iters=4000)
 print(prob.status,prob.value,eta.value,D.value,eps.value,ee.value,flush=True)
 if eta.value is not None:np.savez('fix%d%d%d%d.npz'%(K,J,I,T),*[a.value for a in X])
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
